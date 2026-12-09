=============================================================================================
Google Protocol Buffers support in TWS API
=============================================================================================

Protocol Buffers files are generated with certain proto compiler version. These version numbers are listed below.
It is customer responsibility to generate proto files if installed proto compiler version doesn't match with version of provided proto files.
More about Protocol Buffers versions support: https://protobuf.dev/support/version-support/
To support protobuf the following new software is required:


---------------------------------------------------------------------------------------------
Java
---------------------------------------------------------------------------------------------
Protobuf Java version 4.36.2. Jar required: protobuf-java-4.36.2.jar - this jar is located in source\javaclient\jars
Latest version can be downloaded from "https://mvnrepository.com/artifact/com.google.protobuf/protobuf-java" to include to Java API project.
To generate Java proto file, goto "source" directory and run:
    protoc --proto_path=./proto --java_out=./javaclient proto/*.proto


---------------------------------------------------------------------------------------------
C++
---------------------------------------------------------------------------------------------
Protobuf C++ version 7.36.2

------------------------------------------------------
С++ Windows
------------------------------------------------------
To build and run C++ application under Windows the following software is required: Protobuf C++ library.

Manually download, build and install Protobuf C++ library:

Prerequisites
	Visual Studio 2022 with "Desktop development with C++" workload installed
	CMake (bundled with VS2022, or install standalone from cmake.org)
	Git for Windows
	Internet connection (CMake will auto-download Abseil dependency if not present locally)
	
All commands below should be executed from Windows Powershell:

Step 1: Clone the Desired Version
	a) Check available release tags first
		mkdir C:\Users\<user>\MyApps\protobuf-src
		cd C:\Users\<user>\MyApps\protobuf-src
		git ls-remote --tags https://github.com/protocolbuffers/protobuf.git | Select-String "v36"

	b) Clone the Protobuf Repository
		git clone --branch v36.2 https://github.com/protocolbuffers/protobuf.git
		cd protobuf

Step 2: Create a Build Directory
	mkdir build
	cd build

Step 3: Configure with CMake
	cmake .. -G "Visual Studio 17 2022" -A x64 -DCMAKE_INSTALL_PREFIX="C:/protobuf-install" -Dprotobuf_BUILD_TESTS=OFF -Dprotobuf_MSVC_STATIC_RUNTIME=OFF -Dprotobuf_INSTALL=ON -Dprotobuf_WITH_ZLIB=OFF -DABSL_ENABLE_INSTALL=ON -DBUILD_SHARED_LIBS=OFF -DCMAKE_CXX_STANDARD=17 -DCMAKE_CXX_STANDARD_REQUIRED=ON

Step 4: Build Both Configurations
	cmake --build . --config Release --parallel
	cmake --build . --config Debug --parallel
This can take 10–30+ minutes per configuration depending on CPU, since Abseil + Protobuf is a large codebase.

Step 5: Install to Separate Debug/Release Directories
	cmake --install . --config Release --prefix "C:/protobuf-install/release"
	cmake --install . --config Debug --prefix "C:/protobuf-install/debug"

Step 6: Verify Installation
	Get-ChildItem C:\protobuf-install\release\lib\*.lib | Measure-Object
	Get-ChildItem C:\protobuf-install\debug\lib\*.lib | Measure-Object
Both counts should match (expect ~90+ .lib files — most are Abseil components, which protobuf depends on).

Step 7: Collect Full Library Lists (Needed for Linking)
	$releaseLibs = (Get-ChildItem C:\protobuf-install\release\lib\*.lib).Name -join ";"
	$releaseLibs
	$debugLibs = (Get-ChildItem C:\protobuf-install\debug\lib\*.lib).Name -join ";"
	$debugLibs
Copy both outputs — you'll need them in the next step.

Step 8: Integrate with VS2022 Project (No .vcxproj Changes)
Create a file named Directory.Build.props in the same folder as .vcxproj. MSBuild automatically discovers and applies this file — no manual project editing or Property Manager steps required.

	<?xml version="1.0" encoding="utf-8"?>
	<Project>
	  <ItemDefinitionGroup Condition="'$(Configuration)'=='Release'">
	    <ClCompile>
	      <AdditionalIncludeDirectories>C:\protobuf-install\release\include;%(AdditionalIncludeDirectories)</AdditionalIncludeDirectories>
	      <RuntimeLibrary>MultiThreadedDLL</RuntimeLibrary>
	    </ClCompile>
	    <Link>
	      <AdditionalLibraryDirectories>C:\protobuf-install\release\lib;%(AdditionalLibraryDirectories)</AdditionalLibraryDirectories>
	      <AdditionalDependencies>PASTE_RELEASE_LIBS_HERE;%(AdditionalDependencies)</AdditionalDependencies>
	    </Link>
	  </ItemDefinitionGroup>

	  <ItemDefinitionGroup Condition="'$(Configuration)'=='Debug'">
	    <ClCompile>
	      <AdditionalIncludeDirectories>C:\protobuf-install\debug\include;%(AdditionalIncludeDirectories)</AdditionalIncludeDirectories>
	      <RuntimeLibrary>MultiThreadedDebugDLL</RuntimeLibrary>
	    </ClCompile>
	    <Link>
	      <AdditionalLibraryDirectories>C:\protobuf-install\debug\lib;%(AdditionalLibraryDirectories)</AdditionalLibraryDirectories>
	      <AdditionalDependencies>PASTE_DEBUG_LIBS_HERE;%(AdditionalDependencies)</AdditionalDependencies>
	    </Link>
	  </ItemDefinitionGroup>

	  <ItemDefinitionGroup>
	    <ClCompile>
	      <LanguageStandard>stdcpp17</LanguageStandard>
	    </ClCompile>
	  </ItemDefinitionGroup>
	</Project>

Replace PASTE_RELEASE_LIBS_HERE and PASTE_DEBUG_LIBS_HERE with the semicolon-separated lists collected in Step 7.

Step 9: To generate C++ proto file, goto "source" directory and run:
	protoc --proto_path=./proto --cpp_out=./cppclient/client/protobuf proto/*.proto


------------------------------------------------------
С++ Linux
------------------------------------------------------
To build and run C++ application under Linux the following software is required: Protobuf for Linux library.

Manually download, build and install Protobuf for Linux library:

Step 1: Install Build Dependencies
	sudo apt update
	sudo apt install -y autoconf automake libtool curl make g++ unzip cmake git pkg-config

Step 2: Clone the Desired Version
	a) Check available release tags first
		git clone https://github.com/protocolbuffers/protobuf.git ~/protobuf
		cd ~/protobuf
		git tag -l | sort -V | tail -20
	b) Checkout the version you want (example: v36.2):
		git checkout v36.2
		git submodule update --init --recursive

Step 3: Build Using CMake
	cd ~/protobuf
	mkdir build && cd build
	cmake .. -DCMAKE_BUILD_TYPE=Release -DCMAKE_POSITION_INDEPENDENT_CODE=ON -Dprotobuf_BUILD_SHARED_LIBS=ON -Dprotobuf_BUILD_TESTS=OFF -Dprotobuf_ABSL_PROVIDER=package -DCMAKE_INSTALL_PREFIX=/usr/local
	make -j$(nproc)

Step 4: Install
	sudo make install
	sudo ldconfig

Step 5: Verify Installation
	protoc --version
	pkg-config --modversion protobuf
	pkg-config --cflags --libs protobuf
	ldconfig -p | grep protobuf

Step 6: To generate C++ proto file, goto "source" directory and run:
	protoc --proto_path=./proto --experimental_allow_proto3_optional --cpp_out=./cppclient/client/protobuf proto/*.proto


---------------------------------------------------------------------------------------------
C#
---------------------------------------------------------------------------------------------
Protobuf C#(.NET) version 3.36.2

The following software is required: Google.Protobuf package for .NET
To install the above do the following:
    in Visual Studio run NuGet PM: Tools -> NuGet Package Manager -> Package Manager Console
    in console run: Install-Package Google.Protobuf

"Google.Protobuf package for .NET" can be installed from https://nuget.org/packages/google.protobuf/ (This site is owned and maintained by Microsoft Corp)

To generate C# proto file, goto "source" directory and run:
    protoc --proto_path=./proto --csharp_out=./csharpclient/client/protobuf proto/*.proto


---------------------------------------------------------------------------------------------
Python
---------------------------------------------------------------------------------------------
Protobuf Python version 7.36.2

To run Python application locally the following is required: Protobuf for Python library
To install the above run the following commands:
    pip install protobuf

To generate Python proto file, goto "source" directory and run:
    protoc --proto_path=./proto --python_out=./pythonclient/ibapi/protobuf proto/*.proto

License
-------

Copyright (C) 2013-2026  Interactive Brokers LLC

This program is free software: you can redistribute it and/or modify
it under the terms of the GNU General Public License as published by
the Free Software Foundation, either version 3 of the License, or
(at your option) any later version.

This program is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
GNU General Public License for more details.

You should have received a copy of the GNU General Public License
along with this program. If not, see <https://www.gnu.org/licenses/>.
